/**
 * preload.js — safe desktop bridge for EAA-Scan.
 * Exposes only vetted operations; no Node/Electron APIs reach the page.
 */
const { contextBridge, ipcRenderer } = require('electron');

contextBridge.exposeInMainWorld('eaaDesktop', {
  isDesktop: true,
  version: '1.4.0',
  saveEvidence: (ref, files) => ipcRenderer.invoke('eaa:save-evidence', ref, files),
  openReportsFolder: () => ipcRenderer.invoke('eaa:open-reports-folder')
});
